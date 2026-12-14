import Navier.XPatchCallerAssemblyCapture.TableEntries
import Navier.XPatchNormalSampleCapture.Observation

/-! The emitted X preparation fills its three reserved vectors in axis
order. The outward enclosures apply to the words of those same vectors. -/

namespace Navier.XPatchCallerAssemblyCapture

open Aeneas Aeneas.Std Result WP
open NavierXPatchCallerAssemblyCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch
  (PeriodicPatch3 PatchTraction3 PatchTraction3Limits RationalTurn3 TurnSpan3)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout)
open Navier.Grid3
open Navier.Grid3.FaceTable (wordOfFin)
open Navier.XPatchNormalSampleBoundCapture
open NavierXPatchCallerCapture (StressRead)
open NavierXPatchCallerCapture.cartesian.stokes3.stress (StaggeredStress3)

set_option autoImplicit false

noncomputable section

private abbrev AxisTables := Std.Array Table 3#usize
private abbrev Shape := Std.Array Usize 3#usize

private def arrayAt {T : Type} {n : Usize} (values : Std.Array T n) (index : Fin n.val) : T :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

private theorem array_read {T : Type} {n : Usize} (values : Std.Array T n) (index : Usize)
    (inside : index.val < n.val) :
    Std.Array.index_usize values index = ok (arrayAt values ⟨index.val, inside⟩) := by
  have bound : index.val < values.length := by rw [Std.Array.length, values.property]; exact inside
  obtain ⟨_, called, read⟩ := spec_imp_exists (Std.Array.index_usize_spec _ _ bound)
  simpa only [arrayAt, read] using called

private abbrev slotX : Fin (3#usize).val := ⟨0, by decide⟩
private abbrev slotY : Fin (3#usize).val := ⟨1, by decide⟩
private abbrev slotZ : Fin (3#usize).val := ⟨2, by decide⟩

private theorem component_at (shape : Shape) (slot : Fin (3#usize).val) :
    component shape slot.val = arrayAt shape slot :=
  getElem!_pos shape.val slot.val (by rw [shape.property]; exact slot.isLt)

/-- Native axis order and diagonal column in the actual returned X patch. -/
structure XTablesSupplied (point : PointCall) (integral : IntegralCall) (shape : Shape)
    (patch : PeriodicPatch3) (tables : AxisTables) : Prop where
  x : TableSupplied point integral (component shape 0) true 0#usize patch (arrayAt tables slotX)
  y : TableSupplied point integral (component shape 1) false 0#usize patch (arrayAt tables slotY)
  z : TableSupplied point integral (component shape 2) false 1#usize patch (arrayAt tables slotZ)

/-- Recover each axis's stored rows from the same recorded native scan. -/
theorem prepare_x_tables_supplied (point : PointCall) (integral : IntegralCall)
    (shape : Shape) (patch : PeriodicPatch3) (startX startY startZ : Table)
    (emptyX : startX.val = []) (emptyY : startY.val = []) (emptyZ : startZ.val = [])
    (budget after : Stokes3Budget) (costs : U64 × U64) (out : AxisTables)
    (scan : XTableScan point integral shape patch startX startY startZ budget after costs out) :
    XTablesSupplied point integral shape patch out := by
  refine ⟨?_, ?_, ?_⟩
  · rw [component_at shape slotX]
    exact prepare_table_supplied point integral _ true _ patch startX _ emptyX _ _ _ scan.x
  · rw [component_at shape slotY]
    exact prepare_table_supplied point integral _ false _ patch startY _ emptyY _ _ _ scan.y
  · rw [component_at shape slotZ]
    exact prepare_table_supplied point integral _ false _ patch startZ _ emptyZ _ _ _ scan.z

private def startValue (turn : RationalTurn3) : ℝ :=
  (XPatchPressure.TurnWords.mk turn.numerator turn.denominator).value

private def spanValue (span : TurnSpan3) : ℝ :=
  (XPatchPressure.TurnWords.mk span.numerator span.denominator).value

private def stored (weight : PatchWeight3) : XPatchPressure.StoredWeight :=
  ⟨weight.lower, weight.upper⟩

/-- Numerical law for an exact successful point call in the diagonal column. -/
def PointOutward (point : PointCall) (count : Usize) (plane : RationalTurn3) : Prop :=
  ∀ (i : Fin count.val) (before after : WeightWork) (weight : PatchWeight3)
    (back : WeightWork → WeightWork),
    point count (wordOfFin count i) 1#u8 plane before = ok (.Ok weight, after, back) →
      (stored weight).contains (XPatchPressure.point count.val (startValue plane) i)

/-- Numerical law for an exact successful tangent call in the diagonal column. -/
def IntegralOutward (integral : IntegralCall) (count : Usize) (start : RationalTurn3)
    (span : TurnSpan3) : Prop :=
  ∀ (i : Fin count.val) (before after : WeightWork) (weight : PatchWeight3)
    (back : WeightWork → WeightWork),
    integral count (wordOfFin count i) 1#u8 start span before = ok (.Ok weight, after, back) →
      (stored weight).contains (XPatchPressure.integral count.val (startValue start) (spanValue span) i)

private abbrev firstTangent : Fin (2#usize).val := ⟨0, by decide⟩
private abbrev secondTangent : Fin (2#usize).val := ⟨1, by decide⟩

/-- The three supplier laws needed for this shape and these original X-patch
turn words. The diagonal X reduction reads offset one on all three axes. -/
structure XWeightLaws (point : PointCall) (integral : IntegralCall)
    (shape : Shape) (patch : PeriodicPatch3) : Prop where
  x : PointOutward point (component shape 0) patch.plane
  y : IntegralOutward integral (component shape 1)
    (arrayAt patch.starts firstTangent) (arrayAt patch.spans firstTangent)
  z : IntegralOutward integral (component shape 2)
    (arrayAt patch.starts secondTangent) (arrayAt patch.spans secondTangent)

private theorem point_row (point : PointCall) (integral : IntegralCall) (count : Usize)
    (patch : PeriodicPatch3) (i : Fin count.val) (row : TableRow)
    (law : PointOutward point count patch.plane)
    (supplied : RowSupplied point integral count (wordOfFin count i) true 0#usize patch row) :
    (stored (diagonalWeight row)).contains (XPatchPressure.point count.val (startValue patch.plane) i) := by
  obtain ⟨before, after, back, actual⟩ :=
    RowSupplied.diagonal point integral count (wordOfFin count i) true 0#usize patch row supplied
  obtain ⟨budget, providerBack, _, called, _⟩ := actual
  exact law i {before with budget} after (diagonalWeight row) providerBack called

private theorem integral_row (point : PointCall) (integral : IntegralCall) (count : Usize)
    (patch : PeriodicPatch3) (i : Fin count.val) (tangent : Usize)
    (inside : tangent.val < (2#usize).val) (row : TableRow)
    (law : IntegralOutward integral count (arrayAt patch.starts ⟨tangent.val, inside⟩)
      (arrayAt patch.spans ⟨tangent.val, inside⟩))
    (supplied : RowSupplied point integral count (wordOfFin count i) false tangent patch row) :
    (stored (diagonalWeight row)).contains
      (XPatchPressure.integral count.val (startValue (arrayAt patch.starts ⟨tangent.val, inside⟩))
        (spanValue (arrayAt patch.spans ⟨tangent.val, inside⟩)) i) := by
  obtain ⟨before, after, back, actual⟩ :=
    RowSupplied.diagonal point integral count (wordOfFin count i) false tangent patch row supplied
  obtain ⟨budget, providerBack, _, ⟨start, span, startRead, spanRead, called⟩, _⟩ := actual
  rw [array_read patch.starts tangent inside] at startRead
  rw [array_read patch.spans tangent inside] at spanRead
  have startEq := Result.ok.inj startRead
  have spanEq := Result.ok.inj spanRead
  subst start span
  exact law i {before with budget} after (diagonalWeight row) providerBack called

/-- Transfer supplier enclosures to the very tables read by the signed X fold. -/
theorem XTablesSupplied.outward (point : PointCall) (integral : IntegralCall)
    (p : PreparedRadauTransport3) (out : PatchTraction3)
    (supplied : XTablesSupplied point integral (sourceLayout p).shape out.patch out.tables)
    (laws : XWeightLaws point integral (sourceLayout p).shape out.patch) :
    Geometry.OutwardTables p out := by
  let fit : Push.TablesFit p out := ⟨supplied.x.length, supplied.y.length, supplied.z.length⟩
  refine ⟨fit, ?_⟩
  exact ⟨fun i => point_row point integral _ out.patch i _ laws.x (supplied.x.row i),
    fun i => integral_row point integral _ out.patch i 0#usize (by decide) _ laws.y (supplied.y.row i),
    fun i => integral_row point integral _ out.patch i 1#usize (by decide) _ laws.z (supplied.z.row i)⟩

/-- The actual publication has outward diagonal tables once the numerical
laws for its exact supplier calls are supplied. The prepared owner provides
the shape, and the returned patch provides all original turn words. -/
theorem Publication.tables_outward [NavierSource.ProgramOperations]
    {plan : PlanCall} {point : PointCall} {integral : IntegralCall} {normal shear : StressRead}
    {stress : StaggeredStress3} {patch : PeriodicPatch3} {limits : PatchTraction3Limits}
    {budget after : Stokes3Budget} {out : PatchTraction3}
    (pub : Publication plan point integral normal shear stress patch limits budget out after)
    (p : PreparedRadauTransport3) (inputs : PressureInputs p) (owner : stress.frame = p.candidate)
    (laws : XWeightLaws point integral (sourceLayout p).shape out.patch) :
    Geometry.OutwardTables p out := by
  have shape : stress.frame.velocity.operator.grid.layout.shape = (sourceLayout p).shape := by
    rw [owner, inputs.endpointOperator]
    rfl
  have supplied := prepare_x_tables_supplied point integral _ patch
    pub.reserveX pub.reserveY pub.reserveZ pub.tablesStartEmpty.1 pub.tablesStartEmpty.2.1
    pub.tablesStartEmpty.2.2 pub.polled pub.afterTables _ out.tables pub.tableScan
  rw [shape, ← pub.geometry] at supplied
  exact supplied.outward point integral p out laws

end
end Navier.XPatchCallerAssemblyCapture

/-- info: 'Navier.XPatchCallerAssemblyCapture.prepare_x_tables_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.prepare_x_tables_supplied

/-- info: 'Navier.XPatchCallerAssemblyCapture.XTablesSupplied.outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.XTablesSupplied.outward

/-- info: 'Navier.XPatchCallerAssemblyCapture.Publication.tables_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.Publication.tables_outward
