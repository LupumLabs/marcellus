import Navier.XPatchCallerAssemblyCapture.TableOutward
import Navier.XPatchCallerAssemblyCapture.PointSuccess
import Navier.XPatchCallerAssemblyCapture.IntegralSuccess
import Navier.Grid3.Admission

/-! Use the original emitted weight solvers at the outer preparation's
exact call sites. The two captures use the same three work words. -/

namespace Navier.XPatchCallerAssemblyCapture

open Aeneas Aeneas.Std Result
open NavierXPatchCallerAssemblyCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress (StaggeredStress3)
open cartesian.stokes3.stress.patch
  (PatchTraction3 PatchTraction3Limits PeriodicPatch3 RationalTurn3 TurnSpan3)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open NavierXPatchCallerCapture (StressRead)
open NavierGrid3Source.cartesian.grid3.layout (Layout3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout)
open Navier.Grid3 (ShapeAdmitted Triple component layout_new_success_inv)
open Navier.Grid3.FaceTable (wordOfFin wordOfFin_val)
open Navier.XPatchNormalSampleBoundCapture
open Navier.XPatchIntegralCapture
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false

noncomputable section

private abbrev NativeWork := NavierXPatchWeightPointCapture.cartesian.stokes3.stress.patch.weights.WeightWork
private abbrev Point := NavierXPatchWeightPointCapture.cartesian.stokes3.stress.patch.weights.point
private abbrev Integral := NavierXPatchIntegralCapture.cartesian.stokes3.stress.patch.weights.integral

private def nativeWork (work : WeightWork) : NativeWork := ⟨work.budget, work.modes, work.calls⟩
private def callerWork (work : NativeWork) : WeightWork := ⟨work.budget, work.modes, work.calls⟩

private abbrev NativeEffect := Result (
  core.result.Result PatchWeight3 cartesian.stokes3.stress.patch.PatchTraction3Error ×
  NativeWork × (NativeWork → NativeWork))

private def weightEffect (call : NativeEffect) : WeightEffect := do
  let (result, after, back) ← call
  ok (result, callerWork after, fun w => callerWork (back (nativeWork w)))

private theorem weightEffect_success (call : NativeEffect) (weight : PatchWeight3)
    (after : WeightWork) (back : WeightWork → WeightWork)
    (actual : weightEffect call = ok (.Ok weight, after, back)) :
    ∃ nativeAfter nativeBack, call = ok (.Ok weight, nativeAfter, nativeBack) ∧
      callerWork nativeAfter = after ∧ (fun w => callerWork (nativeBack (nativeWork w))) = back := by
  obtain ⟨⟨status, nativeAfter, nativeBack⟩, called, wrapped⟩ := bind_success call _ _ actual
  have eq := Result.ok.inj wrapped
  have sameStatus : status = .Ok weight := congrArg Prod.fst eq
  rw [sameStatus] at called
  exact ⟨nativeAfter, nativeBack, called,
    congrArg (fun effect => effect.2.1) eq, congrArg (fun effect => effect.2.2) eq⟩

/-- The actual emitted point solver supplies the caller's point effect. -/
def pointSupplier : PointCall := fun count index offset plane before =>
  weightEffect (Point count index offset plane (nativeWork before))

/-- The actual emitted integral solver supplies the caller's tangent effect. -/
def integralSupplier : IntegralCall := fun count index offset start span before =>
  weightEffect (Integral count index offset start span (nativeWork before))

/-- Each actual supplier callback preserves the complete budget of a later
work state, including when both offset columns have been prepared. -/
theorem native_weight_budget_laws : WeightBudgetLaws pointSupplier integralSupplier := by
  constructor
  · intro count index offset plane before after weight back actual later
    obtain ⟨nativeAfter, nativeBack, run, _, sameBack⟩ :=
      weightEffect_success (Point count index offset plane (nativeWork before)) weight after back actual
    rw [← sameBack]
    exact PointSuccess.preserves_budget count index offset plane (nativeWork before) nativeAfter weight nativeBack
      run (nativeWork later)
  · intro count index offset start span before after weight back actual later
    obtain ⟨nativeAfter, nativeBack, run, _, sameBack⟩ :=
      weightEffect_success (Integral count index offset start span (nativeWork before)) weight after back actual
    rw [← sameBack]
    exact IntegralSuccess.preserves_budget count index offset start span (nativeWork before) nativeAfter weight nativeBack
      run (nativeWork later)

/-- Every actual successful diagonal point call supplies its outward interval. -/
theorem point_supplier_outward (count : Usize) (plane : RationalTurn3)
    (reduced : plane.numerator.val < plane.denominator.val)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2^53) :
    PointOutward pointSupplier count plane := by
  intro i before after weight back actual
  let word := wordOfFin count i
  have indexValue : word.val = i.val := wordOfFin_val count i
  have inside : word.val < count.val := indexValue ▸ i.isLt
  have sameIndex : (⟨word.val, inside⟩ : Fin count.val) = i := Fin.ext indexValue
  obtain ⟨nativeAfter, nativeBack, actual, _, _⟩ :=
    weightEffect_success (Point count word 1#u8 plane (nativeWork before)) weight after back actual
  have outward := PointSuccess.encloses count word plane (nativeWork before) nativeAfter weight nativeBack
    reduced countMin countCap inside actual
  change Navier.Grid3.XPatchPressure.StoredWeight.contains ⟨weight.lower, weight.upper⟩
    (Navier.Grid3.XPatchPressure.point count.val ((plane.numerator.val : ℝ) / plane.denominator.val) i)
  simpa only [sameIndex] using outward

/-- Every actual successful diagonal tangent call supplies its outward interval. -/
theorem integral_supplier_outward (count : Usize) (start : RationalTurn3) (span : TurnSpan3)
    (reduced : start.numerator.val < start.denominator.val)
    (spanPositive : 0 < span.numerator.val) (spanUnit : span.numerator.val ≤ span.denominator.val)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2^53) :
    IntegralOutward integralSupplier count start span := by
  intro i before after weight back actual
  let word := wordOfFin count i
  have indexValue : word.val = i.val := wordOfFin_val count i
  have inside : word.val < count.val := indexValue ▸ i.isLt
  have sameIndex : (⟨word.val, inside⟩ : Fin count.val) = i := Fin.ext indexValue
  obtain ⟨nativeAfter, nativeBack, actual, _, _⟩ :=
    weightEffect_success (Integral count word 1#u8 start span (nativeWork before)) weight after back actual
  have outward := IntegralSuccess.encloses count word start span (nativeWork before) nativeAfter weight nativeBack
    reduced spanPositive spanUnit countMin countCap inside actual
  change Navier.Grid3.XPatchPressure.StoredWeight.contains ⟨weight.lower, weight.upper⟩
    (Navier.Grid3.XPatchPressure.integral count.val ((start.numerator.val : ℝ) / start.denominator.val)
      (IntegralBase.spanValue span) i)
  simpa only [sameIndex] using outward

private def atTangent {T : Type} (words : Std.Array T 2#usize) (i : Fin (2#usize).val) : T :=
  words.val[i.val]'(by rw [words.property]; exact i.isLt)

private abbrev ySlot : Fin (2#usize).val := ⟨0, by decide⟩
private abbrev zSlot : Fin (2#usize).val := ⟨1, by decide⟩

/-- Valid original rational words of the three diagonal X supplier calls. -/
structure XGeometryAdmitted (patch : PeriodicPatch3) : Prop where
  plane : patch.plane.numerator.val < patch.plane.denominator.val
  starts : ∀ i, (atTangent patch.starts i).numerator.val < (atTangent patch.starts i).denominator.val
  positive : ∀ i, 0 < (atTangent patch.spans i).numerator.val
  unit : ∀ i, (atTangent patch.spans i).numerator.val ≤ (atTangent patch.spans i).denominator.val

theorem native_weight_laws (shape : Triple) (patch : PeriodicPatch3) (admitted : ShapeAdmitted shape)
    (geometry : XGeometryAdmitted patch) :
    XWeightLaws pointSupplier integralSupplier shape patch := by
  exact ⟨point_supplier_outward _ _ geometry.plane admitted.x_min admitted.x_max,
    integral_supplier_outward _ _ _ (geometry.starts ySlot) (geometry.positive ySlot) (geometry.unit ySlot)
      admitted.y_min admitted.y_max,
    integral_supplier_outward _ _ _ (geometry.starts zSlot) (geometry.positive zSlot) (geometry.unit zSlot)
      admitted.z_min admitted.z_max⟩

/-- Successful emitted publication with the actual point and tangent solvers
has outward diagonal tables on the same retained frame. -/
theorem native_tables_outward [NavierSource.ProgramOperations]
    (p : PreparedRadauTransport3) (inputs : PressureInputs p) (plan : PlanCall)
    (normal shear : StressRead) (stress : StaggeredStress3) (owner : stress.frame = p.candidate)
    (patch : PeriodicPatch3) (limits : PatchTraction3Limits)
    (axis : patch.axis = NavierGrid3Source.cartesian.grid3.Axis3.X)
    (budget after : Stokes3Budget) (out : PatchTraction3)
    (actual : cartesian.stokes3.stress.patch.StaggeredStress3.patch_traction
      plan pointSupplier integralSupplier normal shear stress patch limits budget = ok (.Ok out, after))
    (layoutBuilt : Layout3.new (sourceLayout p).shape = ok (some (sourceLayout p)))
    (geometry : XGeometryAdmitted patch) :
    Geometry.OutwardTables p out := by
  obtain ⟨pub⟩ := publishes_x plan pointSupplier integralSupplier normal shear native_weight_budget_laws stress patch limits axis
    budget after out actual
  have admitted := (layout_new_success_inv _ _ layoutBuilt).1
  have laws := native_weight_laws (sourceLayout p).shape patch admitted geometry
  rw [← pub.geometry] at laws
  exact pub.tables_outward p inputs owner laws

end
end Navier.XPatchCallerAssemblyCapture

/-- info: 'Navier.XPatchCallerAssemblyCapture.native_tables_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.native_tables_outward

/-- info: 'Navier.XPatchCallerAssemblyCapture.native_weight_budget_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.native_weight_budget_laws
