import Navier.XPatchPressureRatioCapture.Round
import Navier.XPatchPressureScanCapture.Geometry
import Navier.Grid3.XPatchRadauScaledDual

open Aeneas Aeneas.Std Result
open NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate
open NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.dyadic
open NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.patch_pressure
  (axis_gap chord_gap_lower mean_interval mean_parts)
open NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.patch_pressure
  (PatchInputs tangent_area squared_sums)
open NavierXPatchPressureScanCapture.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchPressureScanCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierXPatchPressureScanCapture.cartesian.stokes3.stress.patch (PatchTraction3 PeriodicPatch3)
open NavierXPatchPressureScanCapture.cartesian.grid3 (Axis3)
open NavierStokes3DyadicShiftCapture (NormalizedWord value)
open NavierStokes3DyadicProductCapture (cmp_returns min_returns)
open Navier.XPatchPressureScanCapture
  (Admitted RepresentsReal UpperPair arrayAt arrayAt_call mean_parts_exact multiply_real
    represents_cast tableWords tables_fit_of_admitted words ySpan zSpan)
open Navier.XPatchPressureLaplacianCapture
  (inverseWord dualAt residualAt laplacian_coefficients_outward inverse_word_matches)
open NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure
  (laplacian_coefficients)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.Grid3
open Navier.Grid3.FaceTable (axisPosition model)
open Navier.Semantics.PressureBounds (centered)
open Navier.RadauEndpointTermsCapture (PressureInputs inverseValues sourceLayout)
open scoped NNReal

namespace Navier.XPatchPressureRatioCapture

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem magnitude_of_mean (patch : PeriodicPatch3) (cells : Usize) (num : I128) (den : U128)
    (parts : mean_parts patch cells = ok (num, den)) : num.val.natAbs < 2 ^ 127 := by
  have numerator := (mean_parts_exact patch cells num den parts).1
  have eq : num.val.natAbs = (ySpan patch).numerator.val * (zSpan patch).numerator.val := by
    rw [numerator, Int.natAbs_mul]
    rfl
  have fit (w : U32) : w.val < 2 ^ 32 := w.hBounds
  rw [eq]
  calc
    _ ≤ (ySpan patch).numerator.val * 2 ^ 32 := Nat.mul_le_mul_left _ (fit _).le
    _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right (fit _) (by decide)
    _ < 2 ^ 127 := by decide

/-- The actual mean constructor encloses the exact fraction of the original
span words and cell count preserved by the admission and scan. -/
theorem mean_interval_outward (patch : PeriodicPatch3) (cells : Usize) (out : Enclosure)
    (actual : mean_interval patch cells = ok (.Ok out)) :
    ∃ num den, mean_parts patch cells = ok (num, den) ∧ 0 < den.val ∧
      RepresentsReal out ((num.val : ℝ) / den.val) := by
  unfold mean_interval at actual
  obtain ⟨⟨num, den⟩, parts, interval⟩ := bind_ok (mean_parts patch cells) _ _ actual
  exact ⟨num, den, parts, ratio_represents_real num den out
    (magnitude_of_mean patch cells num den parts) interval⟩

/-- The signed square scan uses the newly checked mean, on the same admitted
candidate, weights, area and original stored inverse spacing. -/
theorem scan_operands_rounded (prepared : PreparedRadauTransport3) (obs : PatchTraction3)
    (reference dual : Slice U64) (inputs : PatchInputs)
    (selected : Admitted prepared obs reference dual inputs)
    (layout : AdmittedIntegerLayout inputs.grid.layout)
    (outward : XPatchPressure.TablesEnclose (words inputs) (tableWords inputs (tables_fit_of_admitted selected)))
    (coefficients : Array Enclosure 3#usize)
    (coeffCall : laplacian_coefficients prepared = ok (.Ok coefficients))
    (inverse : Axis3 → ℝ≥0)
    (inverseWords : ∀ axis, (inverse axis : ℝ) = rationalWord (inverseWord prepared.candidate.velocity.operator axis))
    (area mean : Enclosure) (areaCall : tangent_area inputs.grid = ok (.Ok area))
    (meanCall : mean_interval inputs.patch inputs.cells = ok (.Ok mean))
    (budget after : Stokes3Budget) (out : Array Enclosure 2#usize)
    (actual : squared_sums inputs coefficients area mean budget = ok (.Ok out, after)) :
    let laplace := (model inputs.grid.layout layout inverse).laplacian
    let pError := fun i => (residualAt selected.fields i : ℝ)
    let w := fun i => (dualAt selected.fields i : ℝ)
    let row := centered (XPatchPressure.signedRow layout (words inputs))
    UpperPair out (∑ i, (row i - laplace w i) ^ 2) (∑ i, laplace pError i ^ 2) := by
  obtain ⟨num, den, meanParts, _, meanRep⟩ := mean_interval_outward inputs.patch inputs.cells mean meanCall
  exact Navier.XPatchPressureScanCapture.scan_operands prepared obs reference dual inputs selected layout
    outward coefficients coeffCall inverse inverseWords area mean areaCall num den meanParts meanRep budget after out actual

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

/-- The retained axis supplier gives a lower rounded word for the exact chord
term associated with this original count and squared inverse spacing. -/
theorem axis_gap_lower (count : Usize) (coefficient : Enclosure) (coeff : ℝ)
    (represented : RepresentsReal coefficient coeff) (out : dyadic.Dyadic)
    (actual : axis_gap count coefficient = ok (.Ok out)) :
    NormalizedWord out.mantissa out.exponent ∧ (value out : ℝ) ≤ 16 * coeff / (count.val : ℝ) ^ 2 := by
  let wide := UScalar.cast .U128 count
  have castCall : (lift (UScalar.cast .U128 count) : Result U128) = ok wide := rfl
  have wideVal : wide.val = count.val := by
    apply UScalar.cast_val_mod_pow_greater_numBits_eq
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  unfold axis_gap at actual
  rw [castCall, bind_tc_ok] at actual
  obtain ⟨square, squared, actual⟩ := bind_ok (wide * wide : Result U128) _ _ actual
  have squareVal : square.val = count.val * count.val := by
    change UScalar.mul wide wide = ok square at squared
    have property := UScalar.mul_equiv wide wide
    rw [squared] at property
    rw [property.2.1, wideVal]
  obtain ⟨status, ratioCall, actual⟩ := bind_ok (Enclosure.from_narrow_ratio 16#i128 square) _ _ actual
  cases status with
  | Err refusal => cases actual
  | Ok factor =>
    simp only [branch_ok, bind_tc_ok] at actual
    obtain ⟨status, productCall, actual⟩ := bind_ok (Enclosure.multiply coefficient factor) _ _ actual
    cases status with
    | Err refusal => cases actual
    | Ok interval =>
      simp only [branch_ok, bind_tc_ok, Enclosure.lower] at actual
      have same : interval.lo = out := core.result.Result.Ok.inj (Result.ok.inj actual)
      have factorRep := (ratio_represents_real _ _ _ (by decide) ratioCall).2
      have factorExact : RepresentsReal factor (16 / (count.val : ℝ) ^ 2) := by
        simpa only [squareVal, Nat.cast_mul, pow_two, show (16#i128).val = 16 by rfl,
          Int.cast_ofNat] using factorRep
      have product := multiply_real represented factorExact productCall
      constructor
      · rw [← same]; exact product.1.1
      · rw [← same]
        calc
          _ ≤ coeff * (16 / (count.val : ℝ) ^ 2) := product.2.1
          _ = 16 * coeff / (count.val : ℝ) ^ 2 := by ring

private theorem normal_zero : NormalizedWord Dyadic.ZERO.mantissa Dyadic.ZERO.exponent := by
  change NormalizedWord
    NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO.mantissa
    NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO.exponent
  rw [NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO.eq_def]
  rfl

private theorem value_zero : value Dyadic.ZERO = 0 := by
  change value NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO = 0
  rw [NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO.eq_def]
  norm_num [value]

private theorem le_word (x y : dyadic.Dyadic) (xn : NormalizedWord x.mantissa x.exponent)
    (yn : NormalizedWord y.mantissa y.exponent) :
    NavierXPatchPressureRatioCapture.core.cmp.PartialOrd.le.default
      Dyadic.Insts.CoreCmpPartialOrdDyadic x y = ok (decide (value x ≤ value y)) := by
  unfold NavierXPatchPressureRatioCapture.core.cmp.PartialOrd.le.default
    Aeneas.Std.core.cmp.PartialOrd.le.default Aeneas.Std.core.cmp.PartialOrd.le_body
  change (do
    let z ← NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp x y
    ok (decide (z = some Ordering.lt ∨ z = some Ordering.eq))) = _
  simp only [NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp,
    cmp_returns x y xn yn, bind_tc_ok, Option.some.injEq, compare_lt_iff_lt, compare_eq_iff_eq,
    le_iff_lt_or_eq]

/-- Successful native admission yields a positive lower bound for the least
exact chord term. It follows X, Y, min(X,Y), Z, then the final native minimum. -/
theorem chord_gap_outward (shape : Array Usize 3#usize) (coefficients : Array Enclosure 3#usize)
    (exact : Axis3 → ℝ)
    (represented : ∀ axis, RepresentsReal (arrayAt coefficients (axisPosition axis)) (exact axis))
    (gap : dyadic.Dyadic) (actual : chord_gap_lower shape coefficients = ok (.Ok gap)) :
    NormalizedWord gap.mantissa gap.exponent ∧ 0 < value gap ∧
      ∀ axis, (value gap : ℝ) ≤ 16 * exact axis / ((arrayAt shape (axisPosition axis)).val : ℝ) ^ 2 := by
  let nx := arrayAt shape (axisPosition .X)
  let ny := arrayAt shape (axisPosition .Y)
  let nz := arrayAt shape (axisPosition .Z)
  let cx := arrayAt coefficients (axisPosition .X)
  let cy := arrayAt coefficients (axisPosition .Y)
  let cz := arrayAt coefficients (axisPosition .Z)
  have callNX : Array.index_usize shape 0#usize = ok nx := arrayAt_call shape (axisPosition .X)
  have callNY : Array.index_usize shape 1#usize = ok ny := arrayAt_call shape (axisPosition .Y)
  have callNZ : Array.index_usize shape 2#usize = ok nz := arrayAt_call shape (axisPosition .Z)
  have callCX : Array.index_usize coefficients 0#usize = ok cx := arrayAt_call coefficients (axisPosition .X)
  have callCY : Array.index_usize coefficients 1#usize = ok cy := arrayAt_call coefficients (axisPosition .Y)
  have callCZ : Array.index_usize coefficients 2#usize = ok cz := arrayAt_call coefficients (axisPosition .Z)
  unfold chord_gap_lower at actual
  simp only [callNX, callNY, callNZ, callCX, callCY, callCZ, bind_tc_ok] at actual
  obtain ⟨status, callX, actual⟩ := bind_ok (axis_gap nx cx) _ _ actual
  cases status
  case Err err => cases actual
  case' Ok x => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, callY, actual⟩ := bind_ok (axis_gap ny cy) _ _ actual
  cases status
  case Err err => cases actual
  case' Ok y => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨xn, xb⟩ := axis_gap_lower nx cx (exact .X) (represented .X) x callX
  obtain ⟨yn, yb⟩ := axis_gap_lower ny cy (exact .Y) (represented .Y) y callY
  obtain ⟨xy, xyCall, xyn, xyVal⟩ := min_returns x y xn yn
  change Aeneas.Std.core.cmp.Ord.min.trait_default Dyadic.Insts.CoreCmpOrd x y = ok xy at xyCall
  rw [xyCall, bind_tc_ok] at actual
  obtain ⟨status, callZ, actual⟩ := bind_ok (axis_gap nz cz) _ _ actual
  cases status
  case Err err => cases actual
  case' Ok z => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨zn, zb⟩ := axis_gap_lower nz cz (exact .Z) (represented .Z) z callZ
  obtain ⟨lower, lowerCall, lowerNormal, lowerVal⟩ := min_returns xy z xyn zn
  change Aeneas.Std.core.cmp.Ord.min.trait_default Dyadic.Insts.CoreCmpOrd xy z = ok lower at lowerCall
  rw [lowerCall, bind_tc_ok, le_word lower _ lowerNormal normal_zero, bind_tc_ok, value_zero] at actual
  by_cases h : value lower ≤ 0
  · simp only [h, decide_true, if_true] at actual
    cases actual
  · simp only [h, decide_false, Bool.false_eq_true, if_false] at actual
    have same : lower = gap := core.result.Result.Ok.inj (Result.ok.inj actual)
    subst gap
    rw [xyVal] at lowerVal
    have lx : value lower ≤ value x := by rw [lowerVal]; exact (min_le_left _ _).trans (min_le_left _ _)
    have ly : value lower ≤ value y := by rw [lowerVal]; exact (min_le_left _ _).trans (min_le_right _ _)
    have lz : value lower ≤ value z := by rw [lowerVal]; exact min_le_right _ _
    refine ⟨lowerNormal, lt_of_not_ge h, ?_⟩
    intro axis
    cases axis
    · exact (show (value lower : ℝ) ≤ value x by exact_mod_cast lx).trans xb
    · exact (show (value lower : ℝ) ≤ value y by exact_mod_cast ly).trans yb
    · exact (show (value lower : ℝ) ≤ value z by exact_mod_cast lz).trans zb

/-- Join the emitted positive lower gap to the same prepared-candidate grid
and the actual interval coefficients selected for the pressure stencil. -/
theorem chord_gap_prepared (prepared : PreparedRadauTransport3) (obs : PatchTraction3)
    (reference dual : Slice U64) (inputs : PatchInputs)
    (selected : Admitted prepared obs reference dual inputs)
    (pressure : PressureInputs prepared) (coefficients : Array Enclosure 3#usize)
    (coeffCall : laplacian_coefficients prepared = ok (.Ok coefficients))
    (gap : dyadic.Dyadic) (actual : chord_gap_lower inputs.shape coefficients = ok (.Ok gap)) :
    let inverse := inverseValues prepared pressure.inverseNonnegative
    NormalizedWord gap.mantissa gap.exponent ∧ 0 < (value gap : ℝ) ∧
      (value gap : ℝ) ≤ PressureEstimate.chordGap (sourceLayout prepared) inverse := by
  let inverse := inverseValues prepared pressure.inverseNonnegative
  have inverseWords (axis : Axis3) : (inverse axis : ℝ) =
      rationalWord (inverseWord prepared.candidate.velocity.operator axis) :=
    (inverse_word_matches prepared pressure axis).symm
  obtain ⟨x, y, z, coeffs, xRep, yRep, zRep⟩ := laplacian_coefficients_outward prepared coefficients coeffCall
  have exactRep (axis : Axis3) :
      RepresentsReal (arrayAt coefficients (axisPosition axis)) ((inverse axis : ℝ) ^ 2) := by
    rw [coeffs, inverseWords, ← Rat.cast_pow]
    cases axis
    · exact represents_cast xRep.2
    · exact represents_cast yRep.2
    · exact represents_cast zRep.2
  obtain ⟨normal, positive, bound⟩ := chord_gap_outward inputs.shape coefficients _ exactRep gap actual
  have count (axis : Axis3) : (arrayAt inputs.shape (axisPosition axis)).val =
      PressureEstimate.axisCount (sourceLayout prepared) axis := by
    have shape : inputs.shape = (sourceLayout prepared).shape := by
      rw [selected.shape, selected.grid, pressure.endpointOperator]
      rfl
    rw [shape]
    let array := (sourceLayout prepared).shape
    have pick (index : Fin 3) : arrayAt array index = component array index.val := by
      have inside : index.val < array.val.length := by rw [array.property]; exact index.isLt
      rw [component, getElem!_pos array.val index.val inside]
      rfl
    rw [pick]
    cases axis <;> rfl
  have axisLower (axis : Axis3) : (value gap : ℝ) ≤ PressureEstimate.axisChordGap (sourceLayout prepared) inverse axis := by
    simpa only [PressureEstimate.axisChordGap, count] using bound axis
  exact ⟨normal, by exact_mod_cast positive, le_min (axisLower .X) (le_min (axisLower .Y) (axisLower .Z))⟩

end Navier.XPatchPressureRatioCapture

/-- info: 'Navier.XPatchPressureRatioCapture.mean_interval_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.mean_interval_outward

/-- info: 'Navier.XPatchPressureRatioCapture.scan_operands_rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.scan_operands_rounded

/-- info: 'Navier.XPatchPressureRatioCapture.chord_gap_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.chord_gap_outward

/-- info: 'Navier.XPatchPressureRatioCapture.chord_gap_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.chord_gap_prepared
