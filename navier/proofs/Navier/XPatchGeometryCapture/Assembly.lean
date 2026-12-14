import Navier.XPatchGeometryCapture.Meaning
import Navier.XPatchCallerAssemblyCapture.WeightSuppliers

/-! The same constructor words supply the public X assembly's geometry
premise in Y, Z tangent order. -/

namespace Navier.XPatchGeometryCapture

open Aeneas Aeneas.Std Result
open NavierXPatchGeometryCapture
open cartesian.stokes3.stress.patch (PatchOrientation3 PeriodicPatch3 RationalTurn3 TurnSpan3)
open Navier.XPatchCallerAssemblyCapture (XGeometryAdmitted)

set_option autoImplicit false

/-- The turn is the return of the emitted public rational-turn constructor. -/
def TurnConstructed (turn : RationalTurn3) : Prop :=
  ∃ n d, cartesian.stokes3.stress.patch.geometry.RationalTurn3.new n d = ok (.Ok turn)

/-- The span comes from the emitted span constructor or its full-turn constructor. -/
def SpanConstructed (span : TurnSpan3) : Prop :=
  (∃ n d, cartesian.stokes3.stress.patch.geometry.TurnSpan3.new n d = ok (.Ok span)) ∨
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.full = ok span

theorem TurnConstructed.reduced {turn : RationalTurn3} (made : TurnConstructed turn) :
    turn.numerator.val < turn.denominator.val := by
  obtain ⟨n, d, called⟩ := made
  exact (turn_success n d turn called).reduced

theorem SpanConstructed.admitted {span : TurnSpan3} (made : SpanConstructed span) :
    0 < span.numerator.val ∧ span.numerator.val ≤ span.denominator.val := by
  rcases made with ⟨n, d, called⟩ | called
  · have bounds := span_success n d span called
    exact ⟨bounds.positive, bounds.unit⟩
  · have same : span = ⟨1#u32, 1#u32⟩ :=
      Result.ok.inj (called.symm.trans span_full_returns)
    rw [same]
    exact ⟨by decide, le_rfl⟩

private abbrev tangentY : Fin (2#usize).val := ⟨0, by decide⟩
private abbrev tangentZ : Fin (2#usize).val := ⟨1, by decide⟩

private theorem tangent_cases (i : Fin (2#usize).val) : i = tangentY ∨ i = tangentZ := by
  have below : i.val < 2 := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with first | second
  · exact Or.inl (Fin.ext first)
  · exact Or.inr (Fin.ext second)

/-- Constructed plane and tangent words establish the admission of the exact
X patch later passed to the successful assembly. -/
theorem x_geometry_admitted (orientation : PatchOrientation3)
    (plane startY startZ : RationalTurn3) (spanY spanZ : TurnSpan3) (patch : PeriodicPatch3)
    (planeBuilt : TurnConstructed plane) (startYBuilt : TurnConstructed startY)
    (startZBuilt : TurnConstructed startZ) (spanYBuilt : SpanConstructed spanY)
    (spanZBuilt : SpanConstructed spanZ)
    (actual : cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.new
      NavierGrid3Source.cartesian.grid3.Axis3.X orientation plane
      (Std.Array.make 2#usize [startY, startZ]) (Std.Array.make 2#usize [spanY, spanZ]) = ok patch) :
    XGeometryAdmitted patch ∧ patch.axis = NavierGrid3Source.cartesian.grid3.Axis3.X := by
  have same := Result.ok.inj (actual.symm.trans
    (patch_returns NavierGrid3Source.cartesian.grid3.Axis3.X orientation plane
      (Std.Array.make 2#usize [startY, startZ]) (Std.Array.make 2#usize [spanY, spanZ])))
  subst patch
  refine ⟨⟨planeBuilt.reduced, ?_, ?_, ?_⟩, rfl⟩
  · intro i
    rcases tangent_cases i with h | h
    · subst i; exact startYBuilt.reduced
    · subst i; exact startZBuilt.reduced
  · intro i
    rcases tangent_cases i with h | h
    · subst i; exact spanYBuilt.admitted.1
    · subst i; exact spanZBuilt.admitted.1
  · intro i
    rcases tangent_cases i with h | h
    · subst i; exact spanYBuilt.admitted.2
    · subst i; exact spanZBuilt.admitted.2

end Navier.XPatchGeometryCapture

/-- info: 'Navier.XPatchGeometryCapture.x_geometry_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchGeometryCapture.x_geometry_admitted
