import Navier.XPatchPressureScanCapture.Admission
import Navier.XPatchPressureScanCapture.RealIntervals
import Navier.XPatchPressureStencilCapture.Binary64

open Aeneas Aeneas.Std Result
open NavierXPatchPressureScanCapture
open cartesian.grid3
open cartesian.stokes3
open cartesian.stokes3.stress.patch (PeriodicPatch3 TurnSpan3)
open cartesian.stokes3.certificate.patch_pressure
open Navier.Grid3.FaceTable (axisPosition)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem bind_ok {T U : Type} (call : Result T) (next : T → Result U) (out : U)
    (actual : (do let returned ← call; next returned) = ok out) :
    ∃ returned, call = ok returned ∧ next returned = ok out := by
  cases call with
  | fail error => cases actual
  | div => cases actual
  | ok returned => exact ⟨returned, rfl, actual⟩

private theorem picked_word (word : F64) (decoded : binary64.Finite)
    (actual : positive_word word = ok (some decoded)) :
    NavierXPatchPressureLaplacianCapture.binary64.Finite.from_bits word.bits = ok (some decoded) := by
  unfold positive_word NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure.positive_word
    at actual
  have bits : NavierXPatchPressureLaplacianCapture.core.f64.F64.to_bits word = ok word.bits := rfl
  simp only [bits, bind_tc_ok] at actual
  obtain ⟨status, read, rest⟩ := bind_ok
    (NavierXPatchPressureLaplacianCapture.binary64.Finite.from_bits word.bits) _ _ actual
  cases status with
  | none => cases rest
  | some value =>
    change (do
      let allowed ← (if value.negative then ok false else ok (value.magnitude.significand != 0#u64))
      NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some allowed value) = ok (some decoded) at rest
    by_cases negative : value.negative = true
    · simp [negative, NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some] at rest
    · have negative : value.negative = false := Bool.eq_false_of_not_eq_true negative
      by_cases zero : value.magnitude.significand = 0#u64
      · simp [negative, zero, NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some] at rest
      · simp [negative, zero, NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some] at rest
        simpa only [rest] using read

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

private theorem option_some {T E : Type} (item : T) (error : E) :
    NavierXPatchPressureScanCapture.core.option.Option.ok_or (some item) error =
      ok (.Ok item) := rfl

def tangentProduct (grid : Grid3) : ℝ :=
  (rationalWord (arrayAt grid.lengths (axisPosition (.Y : Axis3))).bits : ℝ) *
    (rationalWord (arrayAt grid.lengths (axisPosition (.Z : Axis3))).bits : ℝ)

/-- The actual setup encloses the product of the original Y and Z length words. -/
theorem tangent_area_real (grid : Grid3) (out : Enclosure)
    (actual : tangent_area grid = ok (.Ok out)) :
    RepresentsReal out (tangentProduct grid) := by
  let y := arrayAt grid.lengths (axisPosition (.Y : Axis3))
  let z := arrayAt grid.lengths (axisPosition (.Z : Axis3))
  have callY : Array.index_usize grid.lengths 1#usize = ok y :=
    arrayAt_call grid.lengths (axisPosition (.Y : Axis3))
  have callZ : Array.index_usize grid.lengths 2#usize = ok z :=
    arrayAt_call grid.lengths (axisPosition (.Z : Axis3))
  unfold tangent_area at actual
  simp only [Grid3.impl.lengths, bind_tc_ok, callY, callZ] at actual
  obtain ⟨optY, readY, actual⟩ := bind_ok (positive_word y) _ _ actual
  cases optY
  case none => cases actual
  case' some valueY => simp only [option_some, bind_tc_ok, branch_ok] at actual
  obtain ⟨optZ, readZ, actual⟩ := bind_ok (positive_word z) _ _ actual
  cases optZ
  case none => cases actual
  case' some valueZ => simp only [option_some, bind_tc_ok, branch_ok] at actual
  obtain ⟨status, pointY, actual⟩ := bind_ok (finite_point valueY) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok dy => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨status, pointZ, actual⟩ := bind_ok (finite_point valueZ) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok dz => simp only [bind_tc_ok, branch_ok] at actual
  obtain ⟨yn, yl, yh⟩ := Navier.XPatchPressureStencilCapture.Binary64.finite_point_exact
    y.bits valueY dy (picked_word y valueY readY) pointY
  obtain ⟨zn, zl, zh⟩ := Navier.XPatchPressureStencilCapture.Binary64.finite_point_exact
    z.bits valueZ dz (picked_word z valueZ readZ) pointZ
  have yr : Navier.XPatchPressureLaplacianCapture.Represents dy (rationalWord y.bits) :=
    ⟨yn, yl.le, yh.ge⟩
  have zr : Navier.XPatchPressureLaplacianCapture.Represents dz (rationalWord z.bits) :=
    ⟨zn, zl.le, zh.ge⟩
  exact multiply_real (represents_cast yr) (represents_cast zr) actual

private theorem word_exact (integer : Int) (out : I128)
    (actual : IScalar.tryMk .I128 integer = ok out) : out.val = integer := by
  have property := IScalar.tryMk_eq .I128 integer
  rw [actual] at property
  exact property.1

private theorem cast_u32 (x : U32) (y : I128)
    (actual : I128.Insts.CoreConvertFromU32.from x = ok y) : y.val = x.val :=
  word_exact _ _ actual

private theorem mul_i128 (x y z : I128) (actual : x * y = ok z) : z.val = x.val * y.val := by
  change IScalar.mul x y = ok z at actual
  have property := IScalar.mul_equiv x y
  rw [actual] at property
  exact property.2.2.1

private theorem mul_u128 (x y z : U128) (actual : x * y = ok z) : z.val = x.val * y.val := by
  change UScalar.mul x y = ok z at actual
  have property := UScalar.mul_equiv x y
  rw [actual] at property
  exact property.2.1

def ySpan (patch : PeriodicPatch3) : TurnSpan3 := arrayAt patch.spans ⟨0, by decide⟩
def zSpan (patch : PeriodicPatch3) : TurnSpan3 := arrayAt patch.spans ⟨1, by decide⟩

/-- The captured mean operands read the original span words and the exact
native cell count before any rational reduction or rounding. -/
theorem mean_parts_exact (patch : PeriodicPatch3) (cells : Usize)
    (numerator : I128) (denominator : U128)
    (actual : mean_parts patch cells = ok (numerator, denominator)) :
    numerator.val = ((ySpan patch).numerator.val : Int) * (zSpan patch).numerator.val ∧
      denominator.val = (ySpan patch).denominator.val * (zSpan patch).denominator.val * cells.val := by
  let y := ySpan patch
  let z := zSpan patch
  have yc : Array.index_usize patch.spans 0#usize = ok y := arrayAt_call patch.spans ⟨0, by decide⟩
  have zc : Array.index_usize patch.spans 1#usize = ok z := arrayAt_call patch.spans ⟨1, by decide⟩
  let yd := core.convert.num.FromU128U32.from y.denominator
  let zd := core.convert.num.FromU128U32.from z.denominator
  let count := UScalar.cast .U128 cells
  have ydCall : (lift (core.convert.num.FromU128U32.from y.denominator) : Result U128) = ok yd := rfl
  have zdCall : (lift (core.convert.num.FromU128U32.from z.denominator) : Result U128) = ok zd := rfl
  have countCall : (lift (UScalar.cast .U128 cells) : Result U128) = ok count := rfl
  unfold mean_parts at actual
  simp only [stress.patch.geometry.PeriodicPatch3.spans, stress.patch.geometry.TurnSpan3.numerator,
    stress.patch.geometry.TurnSpan3.denominator, yc, zc, bind_tc_ok, ydCall, zdCall, countCall] at actual
  obtain ⟨yn, ynCall, actual⟩ := bind_ok (I128.Insts.CoreConvertFromU32.from y.numerator) _ _ actual
  obtain ⟨zn, znCall, actual⟩ := bind_ok (I128.Insts.CoreConvertFromU32.from z.numerator) _ _ actual
  obtain ⟨n, nCall, actual⟩ := bind_ok (yn * zn : Result I128) _ _ actual
  obtain ⟨d, dCall, actual⟩ := bind_ok (yd * zd : Result U128) _ _ actual
  obtain ⟨t, tCall, actual⟩ := bind_ok (d * count : Result U128) _ _ actual
  have same := Result.ok.inj actual
  have numEq : n = numerator := congrArg Prod.fst same
  have denEq : t = denominator := congrArg Prod.snd same
  have countVal : count.val = cells.val := by
    apply UScalar.cast_val_mod_pow_greater_numBits_eq
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  subst n t
  constructor
  · rw [mul_i128 _ _ _ nCall, cast_u32 _ _ ynCall, cast_u32 _ _ znCall]
  · rw [mul_u128 _ _ _ tCall, mul_u128 _ _ _ dCall, countVal]
    rw [show yd.val = y.denominator.val from core.convert.num.FromU128U32.from_val_eq _,
      show zd.val = z.denominator.val from core.convert.num.FromU128U32.from_val_eq _]

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.tangent_area_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.tangent_area_real

/-- info: 'Navier.XPatchPressureScanCapture.mean_parts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.mean_parts_exact
