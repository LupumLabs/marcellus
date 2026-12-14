import Navier.XPatchPressureMarginCapture.Funs
import Navier.XPatchPressureRatioCapture.Round
import Navier.XPatchPressureScanCapture.Admission

open Aeneas Aeneas.Std Result
open NavierXPatchPressureMarginCapture
open cartesian.stokes3 (Stokes3Budget Stokes3Error)
open cartesian.stokes3.radau (PreparedRadauTransport3)
open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.certificate (CertificateRefusal)
open cartesian.stokes3.certificate.dyadic (Enclosure)
open cartesian.stokes3.certificate.patch_pressure
open Navier.XPatchPressureRatioCapture (bind_ok)
open Navier.XPatchPressureScanCapture (arrayAt arrayAt_call)

namespace Navier.XPatchPressureMarginCapture

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

private theorem reply_ok {T E U : Type} {first second : T} {left right : U}
    (same : (ok (.Ok first, left) : Result (core.result.Result T E × U)) =
      ok (.Ok second, right)) : first = second ∧ left = right := by
  have fields := Prod.mk.inj (Result.ok.inj same)
  exact ⟨core.result.Result.Ok.inj fields.1, fields.2⟩

/-- The admitted completion charges exactly one additional chunk before it
compares the same returned operands. -/
theorem finish_stages (bounds : Bounds) (radius : binary64.Finite)
    (before after : Stokes3Budget) (passed : Bool)
    (actual : finish_margin bounds radius before = ok (.Ok passed, after)) :
    Stokes3Budget.charge before 1#usize = ok (.Ok (), after) ∧
      compare_margin bounds radius = ok (.Ok passed) := by
  unfold finish_margin at actual
  obtain ⟨⟨status, charged⟩, debit, rest⟩ := bind_ok (Stokes3Budget.charge before 1#usize) _ _ actual
  cases status
  case Err cause => cases rest
  case' Ok allowed => try (with_unfolding_all simp only [branch_ok, bind_tc_ok] at rest)
  obtain ⟨status, comparison, rest⟩ := bind_ok (compare_margin bounds radius) _ _ rest
  cases status with
  | Err cause => cases rest
  | Ok result =>
    simp only [branch_ok, bind_tc_ok] at rest
    obtain ⟨rfl, rfl⟩ := reply_ok rest
    exact ⟨by cases allowed; exact debit, comparison⟩

/-- Refusing the post-scan work chunk returns the budget produced by the
actual charge and never attempts the arithmetic. -/
theorem finish_work_refusal (bounds : Bounds) (radius : binary64.Finite)
    (before after : Stokes3Budget) (cause : Stokes3Error)
    (charge : Stokes3Budget.charge before 1#usize = ok (.Err cause, after)) :
    finish_margin bounds radius before = ok (.Err (Error.Work cause), after) := by
  rw [finish_margin, charge, bind_tc_ok]
  rfl

/-- An arithmetic refusal retains the debit already incurred by the completion. -/
theorem finish_arithmetic_refusal (bounds : Bounds) (radius : binary64.Finite)
    (before after : Stokes3Budget) (cause : CertificateRefusal)
    (charge : Stokes3Budget.charge before 1#usize = ok (.Ok (), after))
    (arithmetic : compare_margin bounds radius = ok (.Err cause)) :
    finish_margin bounds radius before = ok (.Err (Error.Arithmetic cause), after) := by
  simp only [finish_margin, charge, arithmetic, bind_tc_ok]
  rfl

/-- An unadmitted radius is a typed input refusal before invoking the supplier
or charging any work. The raw frame check stays a separate effect parameter. -/
theorem within_radius_refusal (sameFrame : FrameCheck) (prepared : PreparedRadauTransport3)
    (obs : PatchTraction3) (reference dual : Slice U64) (bits : U64) (budget : Stokes3Budget)
    (refused : radius_word bits = ok none) :
    within_margin sameFrame prepared obs reference dual bits budget = ok (.Err .Radius, budget) := by
  rw [within_margin, refused, bind_tc_ok]
  rfl

/-- An outward refusal reaches the caller with the supplier's spent budget. -/
theorem within_supplier_refusal (sameFrame : FrameCheck) (prepared : PreparedRadauTransport3)
    (obs : PatchTraction3) (reference dual : Slice U64) (bits : U64)
    (before scanned : Stokes3Budget) (radius : binary64.Finite)
    (cause : cartesian.stokes3.certificate.patch_pressure.Error)
    (admitted : radius_word bits = ok (some radius))
    (refused : outward sameFrame prepared obs reference dual before = ok (.Err cause, scanned)) :
    within_margin sameFrame prepared obs reference dual bits before = ok (.Err (.Pressure cause), scanned) := by
  unfold within_margin
  rw [admitted, bind_tc_ok]
  have optionCall : NavierXPatchPressureMarginCapture.core.option.Option.ok_or
      (some radius) MarginError.Radius = ok (.Ok radius) := rfl
  rw [optionCall, bind_tc_ok, branch_ok, bind_tc_ok, refused]
  rfl

/-- The successful wrapper uses precisely the original call to `outward`
and hands its result and returned budget to the single completion charge. -/
theorem within_stages (sameFrame : FrameCheck) (prepared : PreparedRadauTransport3)
    (obs : PatchTraction3) (reference dual : Slice U64) (bits : U64)
    (before after : Stokes3Budget) (passed : Bool)
    (actual : within_margin sameFrame prepared obs reference dual bits before = ok (.Ok passed, after)) :
    ∃ (radius : binary64.Finite) (bounds : Bounds) (scanned : Stokes3Budget),
      radius_word bits = ok (some radius) ∧
      outward sameFrame prepared obs reference dual before = ok (.Ok bounds, scanned) ∧
      Stokes3Budget.charge scanned 1#usize = ok (.Ok (), after) ∧
      compare_margin bounds radius = ok (.Ok passed) := by
  unfold within_margin at actual
  obtain ⟨admitted, radiusCall, actual⟩ := bind_ok (radius_word bits) _ _ actual
  cases admitted
  case none => cases actual
  case' some radius =>
    have optionCall : NavierXPatchPressureMarginCapture.core.option.Option.ok_or
        (some radius) MarginError.Radius = ok (.Ok radius) := rfl
    simp only [optionCall, branch_ok, bind_tc_ok] at actual
  obtain ⟨⟨status, scanned⟩, outwardCall, actual⟩ :=
    bind_ok (outward sameFrame prepared obs reference dual before) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok bounds => try simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨⟨status, finished⟩, compared, actual⟩ := bind_ok (finish_margin bounds radius scanned) _ _ actual
  cases status with
  | Err cause => cases actual
  | Ok result =>
    try (with_unfolding_all simp only [branch_ok, bind_tc_ok] at actual)
    obtain ⟨rfl, rfl⟩ := reply_ok actual
    exact ⟨radius, bounds, scanned, radiusCall, outwardCall, finish_stages bounds radius scanned _ _ compared⟩

structure OutwardStages (sameFrame : FrameCheck) (prepared : PreparedRadauTransport3)
    (obs : PatchTraction3) (reference dual : Slice U64) (before scanned : Stokes3Budget) (bounds : Bounds) where
  inputs : PatchInputs
  setup : Stokes3Budget
  coefficients : Array Enclosure 3#usize
  area : Enclosure
  mean : Enclosure
  sums : Array Enclosure 2#usize
  frameCall : sameFrame prepared obs = ok (.Ok ())
  admitCall : admit prepared obs reference dual = ok (.Ok inputs)
  setupCall : Stokes3Budget.charge before 1#usize = ok (.Ok (), setup)
  coefficientCall : laplacian_coefficients prepared = ok (.Ok coefficients)
  areaCall : tangent_area inputs.grid = ok (.Ok area)
  meanCall : mean_interval inputs.patch inputs.cells = ok (.Ok mean)
  gapCall : chord_gap_lower inputs.shape coefficients = ok (.Ok bounds.gap_lower)
  scanCall : squared_sums inputs coefficients area mean setup = ok (.Ok sums, scanned)
  defect : (arrayAt sums ⟨0, by decide⟩).hi = bounds.defect_upper
  residual : (arrayAt sums ⟨1, by decide⟩).hi = bounds.residual_upper

/-- The emitted supplier returns the actual final square-word uppers and the
positive-gap word from the same setup and same extracted mutable budget. -/
theorem outward_stages (sameFrame : FrameCheck) (prepared : PreparedRadauTransport3)
    (obs : PatchTraction3) (reference dual : Slice U64) (before scanned : Stokes3Budget)
    (bounds : Bounds)
    (actual : outward sameFrame prepared obs reference dual before = ok (.Ok bounds, scanned)) :
    Nonempty (OutwardStages sameFrame prepared obs reference dual before scanned bounds) := by
  unfold outward at actual
  obtain ⟨status, frameCall, actual⟩ := bind_ok (sameFrame prepared obs) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok permitted => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, admitCall, actual⟩ := bind_ok (admit prepared obs reference dual) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok inputs => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨⟨status, setup⟩, setupCall, actual⟩ := bind_ok (Stokes3Budget.charge before 1#usize) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok paid => try (with_unfolding_all simp only [branch_ok, bind_tc_ok] at actual)
  obtain ⟨status, coefficientCall, actual⟩ := bind_ok (laplacian_coefficients prepared) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok coefficients => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, areaCall, actual⟩ := bind_ok (tangent_area inputs.grid) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok area => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, meanCall, actual⟩ := bind_ok (mean_interval inputs.patch inputs.cells) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok mean => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, gapCall, actual⟩ := bind_ok (chord_gap_lower inputs.shape coefficients) _ _ actual
  cases status
  case Err cause => cases actual
  case' Ok gap => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨⟨status, drained⟩, scanCall, actual⟩ :=
    bind_ok (squared_sums inputs coefficients area mean setup) _ _ actual
  cases status with
  | Err cause => cases actual
  | Ok sums =>
    have e : Array.index_usize sums 0#usize = ok (arrayAt sums ⟨0, by decide⟩) :=
      arrayAt_call sums ⟨0, by decide⟩
    have p : Array.index_usize sums 1#usize = ok (arrayAt sums ⟨1, by decide⟩) :=
      arrayAt_call sums ⟨1, by decide⟩
    change (do
      let defect ← Array.index_usize sums 0#usize
      let residual ← Array.index_usize sums 1#usize
      let result : core.result.Result Bounds cartesian.stokes3.certificate.patch_pressure.Error :=
        .Ok {defect_upper := defect.hi, residual_upper := residual.hi, gap_lower := gap}
      ok (result, drained)) = ok (.Ok bounds, scanned) at actual
    rw [e, bind_tc_ok, p, bind_tc_ok] at actual
    obtain ⟨rfl, rfl⟩ := reply_ok actual
    exact ⟨⟨inputs, setup, coefficients, area, mean, sums, by cases permitted; exact frameCall, admitCall,
      by cases paid; exact setupCall,
      coefficientCall, areaCall, meanCall, gapCall, scanCall, rfl, rfl⟩⟩

end Navier.XPatchPressureMarginCapture

/-- info: 'Navier.XPatchPressureMarginCapture.finish_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.finish_stages

/-- info: 'Navier.XPatchPressureMarginCapture.finish_work_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.finish_work_refusal

/-- info: 'Navier.XPatchPressureMarginCapture.finish_arithmetic_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.finish_arithmetic_refusal

/-- info: 'Navier.XPatchPressureMarginCapture.within_radius_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.within_radius_refusal

/-- info: 'Navier.XPatchPressureMarginCapture.within_supplier_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.within_supplier_refusal

/-- info: 'Navier.XPatchPressureMarginCapture.within_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.within_stages

/-- info: 'Navier.XPatchPressureMarginCapture.outward_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.outward_stages
