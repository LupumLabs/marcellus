import Navier.XPatchPressureMarginCapture.Compare
import Navier.XPatchPressureMarginCapture.Stages
import Navier.XPatchPressureRatioCapture.Geometry

open Aeneas Aeneas.Std Result
open NavierXPatchPressureMarginCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.radau (PreparedRadauTransport3)
open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.certificate.patch_pressure
open Navier.XPatchPressureScanCapture (Admitted admit_retains observation_grid words tableWords tables_fit_of_admitted)
open Navier.XPatchPressureRatioCapture (scan_operands_rounded chord_gap_prepared)
open Navier.XPatchPressureLaplacianCapture (residualAt dualAt inverse_word_matches)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open NavierStokes3DyadicShiftCapture (value)
open Navier.RadauEndpointTermsCapture (PressureInputs inverseValues sourceLayout)
open Navier.Semantics.PressureBounds (centered)
open Navier.Grid3
open Navier.Grid3.FaceTable (model)

namespace Navier.XPatchPressureMarginCapture

set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

structure OutwardSound {prepared : PreparedRadauTransport3} {obs : PatchTraction3} {reference dual : Slice U64}
    (pressure : PressureInputs prepared) {inputs : PatchInputs}
    (selected : Admitted prepared obs reference dual inputs) (layout : AdmittedIntegerLayout inputs.grid.layout)
    (bounds : Bounds) : Prop where
  normalized : BoundsNormalized bounds
  defectUpper :
    let laplace := (model inputs.grid.layout layout (inverseValues prepared pressure.inverseNonnegative)).laplacian
    let row := centered (XPatchPressure.signedRow layout (words inputs))
    (∑ i, (row i - laplace (fun j => (dualAt selected.fields j : ℝ)) i) ^ 2) ≤ (value bounds.defect_upper : ℝ)
  residualUpper :
    let laplace := (model inputs.grid.layout layout (inverseValues prepared pressure.inverseNonnegative)).laplacian
    (∑ i, laplace (fun j => (residualAt selected.fields j : ℝ)) i ^ 2) ≤ (value bounds.residual_upper : ℝ)
  gapPositive : 0 < (value bounds.gap_lower : ℝ)
  gapLower : (value bounds.gap_lower : ℝ) ≤
    PressureEstimate.chordGap (sourceLayout prepared) (inverseValues prepared pressure.inverseNonnegative)

/-- The operands returned by the captured supplier use the exact signed scan
and positive lower gap of the same admitted candidate. -/
theorem outward_sound {sameFrame : FrameCheck} {prepared : PreparedRadauTransport3} {obs : PatchTraction3}
    {reference dual : Slice U64} {before scanned : Stokes3Budget} {bounds : Bounds}
    (trace : OutwardStages sameFrame prepared obs reference dual before scanned bounds)
    (pressure : PressureInputs prepared) (selected : Admitted prepared obs reference dual trace.inputs)
    (layout : AdmittedIntegerLayout trace.inputs.grid.layout)
    (tables : XPatchPressure.TablesEnclose (words trace.inputs) (tableWords trace.inputs (tables_fit_of_admitted selected))) :
    OutwardSound pressure selected layout bounds := by
  let inverse := inverseValues prepared pressure.inverseNonnegative
  obtain ⟨defect, residual, sums, defectSpec, residualSpec⟩ :=
    scan_operands_rounded prepared obs reference dual trace.inputs selected layout tables trace.coefficients
      trace.coefficientCall inverse (fun axis => (inverse_word_matches prepared pressure axis).symm)
      trace.area trace.mean trace.areaCall trace.meanCall trace.setup scanned trace.sums trace.scanCall
  obtain ⟨normalGap, positiveGap, lowerGap⟩ := chord_gap_prepared prepared obs reference dual trace.inputs
    selected pressure trace.coefficients trace.coefficientCall bounds.gap_lower trace.gapCall
  have defectWord : defect.hi = bounds.defect_upper := by
    have actual := trace.defect
    rw [sums] at actual
    exact actual
  have residualWord : residual.hi = bounds.residual_upper := by
    have actual := trace.residual
    rw [sums] at actual
    exact actual
  refine ⟨⟨?_, ?_, normalGap⟩, ?_, ?_, positiveGap, lowerGap⟩
  · rw [← defectWord]; exact defectSpec.1.2
  · rw [← residualWord]; exact residualSpec.1.2
  · rw [← defectWord]; exact defectSpec.2.2
  · rw [← residualWord]; exact residualSpec.2.2

/-- The actual accepted wrapper compares the exact returned outward words
at the original radius. Its frame premise records the successful native
pointer-identity gate, whose raw-pointer operation is external to Lean. -/
theorem within_margin_sound (sameFrame : FrameCheck) (prepared : PreparedRadauTransport3)
    (obs : PatchTraction3) (frame : obs.frame = prepared.candidate)
    (reference dual : Slice U64) (bits : U64) (before after : Stokes3Budget)
    (pressure : PressureInputs prepared)
    (tables : ∀ (inputs : PatchInputs) (selected : Admitted prepared obs reference dual inputs),
      XPatchPressure.TablesEnclose (words inputs) (tableWords inputs (tables_fit_of_admitted selected)))
    (actual : within_margin sameFrame prepared obs reference dual bits before = ok (.Ok true, after)) :
    ∃ (bounds : Bounds) (scanned : Stokes3Budget)
        (trace : OutwardStages sameFrame prepared obs reference dual before scanned bounds)
        (selected : Admitted prepared obs reference dual trace.inputs)
        (layout : AdmittedIntegerLayout trace.inputs.grid.layout),
      trace.inputs.grid = obs.frame.velocity.operator.grid ∧
      outward sameFrame prepared obs reference dual before = ok (.Ok bounds, scanned) ∧
      Stokes3Budget.charge scanned 1#usize = ok (.Ok (), after) ∧
      OutwardSound pressure selected layout bounds ∧
      0 ≤ (rationalWord bits : ℝ) ∧
      (value bounds.defect_upper : ℝ) * (value bounds.residual_upper : ℝ) ≤
        ((value bounds.gap_lower : ℝ) * (rationalWord bits : ℝ)) ^ 2 := by
  obtain ⟨radius, bounds, scanned, radiusCall, returned, charged, compared⟩ :=
    within_stages sameFrame prepared obs reference dual bits before after true actual
  obtain ⟨trace⟩ := outward_stages sameFrame prepared obs reference dual before scanned bounds returned
  have selected := admit_retains prepared obs reference dual trace.inputs trace.admitCall
  have shape : trace.inputs.grid.layout = sourceLayout prepared := by
    rw [selected.grid, pressure.endpointOperator]
    rfl
  let layout : AdmittedIntegerLayout trace.inputs.grid.layout := shape.symm ▸ pressure.admitted
  have interval := outward_sound trace pressure selected layout (tables trace.inputs selected)
  have exact := compare_margin_true bounds interval.normalized bits radius radiusCall compared
  exact ⟨bounds, scanned, trace, selected, layout, observation_grid frame selected, returned, charged, interval,
    by exact_mod_cast exact.1, by exact_mod_cast exact.2⟩

end Navier.XPatchPressureMarginCapture

/-- info: 'Navier.XPatchPressureMarginCapture.outward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.outward_sound

/-- info: 'Navier.XPatchPressureMarginCapture.within_margin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.within_margin_sound
