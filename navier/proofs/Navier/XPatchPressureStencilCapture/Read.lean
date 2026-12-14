import Navier.XPatchPressureStencilCapture.Binary64
import Navier.Stokes3DyadicSubtractCapture.Subtract

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureStencilCapture
open Navier.SourceProofs.Arithmetic.FiniteDecoding (finite_nonfinite)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open NavierStokes3DyadicShiftCapture (value)
open NavierStokes3DyadicProductCapture (NormalizedEndpoints Contains subtract_enclosure_outward)

namespace Navier.XPatchPressureStencilCapture.Read

open cartesian.stokes3.certificate.patch_pressure
open cartesian.stokes3.certificate.dyadic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private abbrev point :=
  @Fields.read.closure.Insts.CoreOpsFunctionFnPairU64FieldResultEnclosureError.call

private theorem successful_bind {T U : Type} (call : Result T) (next : T → Result U) (result : U)
    (actual : (do let value ← call; next value) = ok result) :
    ∃ value, call = ok value ∧ next value = ok result := by
  cases call with
  | fail error => cases actual
  | div => cases actual
  | ok value => exact ⟨value, rfl, actual⟩

private theorem point_exact (word : U64) (field : Field) (cell : Usize) (output : Enclosure)
    (actual : point cell (word, field) = ok (.Ok output)) :
    NormalizedEndpoints output ∧ value output.lo = rationalWord word ∧ value output.hi = rationalWord word := by
  unfold point Fields.read.closure.Insts.CoreOpsFunctionFnPairU64FieldResultEnclosureError.call at actual
  obtain ⟨decoded, called, rest⟩ :=
    successful_bind (binary64.Finite.from_bits word) _ _ actual
  cases decoded with
  | none => cases rest
  | some finite =>
    obtain ⟨returned, calledPoint, tail⟩ := successful_bind (finite_point finite) _ _ rest
    cases returned with
    | Err reason => cases tail
    | Ok value =>
      have same : value = output := core.result.Result.Ok.inj (Result.ok.inj tail)
      subst output
      exact Binary64.finite_point_exact word finite value called calledPoint

theorem nonfinite_word (word : U64) (field : Field) (cell : Usize)
    (nonfinite : Navier.SourceProofs.Word.exponent word = 2047) :
    point cell (word, field) = ok (.Err (.Nonfinite field cell)) := by
  have refused : binary64.Finite.from_bits word = ok none := finite_nonfinite word nonfinite
  unfold point Fields.read.closure.Insts.CoreOpsFunctionFnPairU64FieldResultEnclosureError.call
  with_unfolding_all
    simp! only [refused, bind_tc_ok]
    rfl

private theorem slice_read {T : Type} (slice : Slice T) (cell : Usize)
    (inside : cell.val < slice.val.length) :
    Slice.index_usize slice cell = ok (slice.val[cell.val]'inside) := by
  obtain ⟨returned, called, preserved⟩ :=
    spec_imp_exists (Slice.index_usize_spec slice cell (by simpa only [Slice.length] using inside))
  simpa only [preserved] using called

private theorem subtract_contact (endpoint reference : Enclosure) :
    Enclosure.subtract endpoint reference =
      NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.capture_roots.subtract_enclosure
        endpoint reference := rfl

/-- The first returned enclosure is the actual endpoint-minus-reference
operand and the second is the exact original dual word, at the same cell. -/
theorem read_encloses (fields : Fields) (cell : Usize) (output : Array Enclosure 2#usize)
    (endpointFits : cell.val < fields.endpoint.val.length)
    (referenceFits : cell.val < fields.reference.val.length)
    (dualFits : cell.val < fields.dual.val.length)
    (actual : Fields.read fields cell = ok (.Ok output)) :
    let p := (fields.endpoint.val[cell.val]'endpointFits).bits
    let r := fields.reference.val[cell.val]'referenceFits
    let w := fields.dual.val[cell.val]'dualFits
    ∃ residual dual, output = Array.make 2#usize [residual, dual] ∧
      NormalizedEndpoints residual ∧ Contains residual (rationalWord p - rationalWord r) ∧
      NormalizedEndpoints dual ∧ value dual.lo = rationalWord w ∧ value dual.hi = rationalWord w := by
  let endpoint := fields.endpoint.val[cell.val]'endpointFits
  let reference := fields.reference.val[cell.val]'referenceFits
  let dual := fields.dual.val[cell.val]'dualFits
  have readP : Slice.index_usize fields.endpoint cell = ok endpoint := slice_read _ _ endpointFits
  have readR : Slice.index_usize fields.reference cell = ok reference := slice_read _ _ referenceFits
  have readW : Slice.index_usize fields.dual cell = ok dual := slice_read _ _ dualFits
  have bits : core.f64.F64.to_bits endpoint = ok endpoint.bits := rfl
  unfold Fields.read at actual
  simp only [readP, bits, readR, readW, bind_tc_ok] at actual
  obtain ⟨p, pCall, rest⟩ := successful_bind (point cell (endpoint.bits, .Endpoint)) _ _ actual
  cases p with
  | Err reason => cases rest
  | Ok endpointBounds =>
    obtain ⟨r, rCall, rest⟩ := successful_bind (point cell (reference, .Reference)) _ _ rest
    cases r with
    | Err reason => cases rest
    | Ok referenceBounds =>
      obtain ⟨w, wCall, rest⟩ := successful_bind (point cell (dual, .Dual)) _ _ rest
      cases w with
      | Err reason => cases rest
      | Ok dualBounds =>
        obtain ⟨status, subtraction, returned⟩ := successful_bind
          (Enclosure.subtract endpointBounds referenceBounds) _ _ rest
        cases status with
        | Err reason => cases returned
        | Ok difference =>
          have same : Array.make 2#usize [difference, dualBounds] = output :=
            core.result.Result.Ok.inj (Result.ok.inj returned)
          obtain ⟨pNormal, pLo, pHi⟩ := point_exact _ _ _ _ pCall
          obtain ⟨rNormal, rLo, rHi⟩ := point_exact _ _ _ _ rCall
          obtain ⟨wNormal, wLo, wHi⟩ := point_exact _ _ _ _ wCall
          have pContains : Contains endpointBounds (rationalWord endpoint.bits) :=
            ⟨pLo.le, pHi.ge⟩
          have rContains : Contains referenceBounds (rationalWord reference) :=
            ⟨rLo.le, rHi.ge⟩
          rw [subtract_contact] at subtraction
          obtain ⟨dNormal, dContains⟩ :=
            subtract_enclosure_outward pNormal rNormal pContains rContains subtraction
          exact ⟨difference, dualBounds, same.symm, dNormal, dContains, wNormal, wLo, wHi⟩

end Navier.XPatchPressureStencilCapture.Read

/-- info: 'Navier.XPatchPressureStencilCapture.Read.read_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureStencilCapture.Read.read_encloses

/-- info: 'Navier.XPatchPressureStencilCapture.Read.nonfinite_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureStencilCapture.Read.nonfinite_word
