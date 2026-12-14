import Navier.XPatchNormalSampleBoundCapture.Scan

open Aeneas Aeneas.Std
open NavierXPatchNormalSampleBoundCapture
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable

namespace Navier.XPatchNormalSampleBoundCapture.Geometry

open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Navier.PeriodicPatchTractionSource
open Push (TablesFit)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def factors (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (cell : Cells (sourceLayout p)) : ℝ × ℝ × ℝ :=
  let w := (geometry obs).words p
  let grid := sourceLayout p
  let xyz := Coordinates.decode grid inputs.admitted cell
  (XPatchPressure.point (nx grid) w.plane.value xyz.1,
    XPatchPressure.integral (ny grid) w.startY.value w.spanY.value xyz.2.1,
    XPatchPressure.integral (nz grid) w.startZ.value w.spanZ.value xyz.2.2)

theorem enclosed_factors (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (outward : OutwardTables p obs) :
    Scan.FactorsEnclosed p inputs obs outward.fits (factors p inputs obs) := by
  intro cell
  let xyz := Coordinates.decode (sourceLayout p) inputs.admitted cell
  exact ⟨outward.enclosure.x xyz.1, outward.enclosure.y xyz.2.1, outward.enclosure.z xyz.2.2⟩

/-- The signed scan has the canonical defect before the common tangent area
and original orientation are applied once. -/
theorem sample_defect (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) :
    XPatchRadauPressure.sampleDefect p inputs (geometry obs) (sampleWords p obs fits)
      (XPatchNormalSample.viscousX p inputs) =
      XPatchPressure.orientation ((geometry obs).words p) *
        (XPatchPressure.lengthProduct ((geometry obs).words p) *
          ∑ cell, Scan.contribution p inputs obs fits (factors p inputs obs) cell) := by
  unfold XPatchRadauPressure.sampleDefect Navier.Semantics.TransientStokes.dot
  dsimp only
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cell _
  simp only [XPatchPressure.rawWeight, XPatchPressure.decode, Scan.contribution, Push.defect, factors]
  ring

end
end Navier.XPatchNormalSampleBoundCapture.Geometry

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Geometry.sample_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Geometry.sample_defect
