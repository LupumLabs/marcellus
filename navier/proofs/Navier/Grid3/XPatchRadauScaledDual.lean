import Navier.Grid3.XPatchRadauPressure

/-! A scaled dual for the same owner-bound Radau X patch. The exact
correction and squared margin can use the unscaled pressure Laplacian. -/

namespace Navier.Grid3.XPatchRadauScaledDual

open Finset FaceTable
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Semantics.CartesianProjection (Model)
open Navier.Semantics.PressureBounds (centered squareSum squareSum_nonnegative)
open Navier.Semantics.TransientStokes (dot)
open XPatchRadauPressure (PatchGeometry sampleDefect)

set_option autoImplicit false

noncomputable section

/-- The original endpoint pressure minus the reference, acted on by `L = -D∇`. -/
def residual (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (pRef : Cells (sourceLayout p) → ℝ) : Cells (sourceLayout p) → ℝ :=
  (model (sourceLayout p) inputs.admitted (inverseValues p inputs.inverseNonnegative)).laplacian
    (pressureValues p inputs 1 - pRef)

/-- The scaled dual `w` represents the same centered signed X row by `L w`. -/
def dualDefect (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) (w : Cells (sourceLayout p) → ℝ) : Cells (sourceLayout p) → ℝ :=
  centered (XPatchPressure.signedRow inputs.admitted (geometry.words p)) -
    (model (sourceLayout p) inputs.admitted (inverseValues p inputs.inverseNonnegative)).laplacian w

/-- The same X load with the correction evaluated as the pairing of `w` and `r`. -/
def correctedReference (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) (viscous pRef w : Cells (sourceLayout p) → ℝ) : ℝ :=
  let words := geometry.words p
  XPatchPressure.orientation words * dot (XPatchPressure.rawWeight inputs.admitted words) viscous +
    PressureDual.observe (XPatchPressure.signedRow inputs.admitted words) pRef +
    dot w (residual p inputs pRef)

def PressureMargin (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) (pRef w : Cells (sourceLayout p) → ℝ) (radius : ℝ) : Prop :=
  squareSum (dualDefect p inputs geometry w) * squareSum (residual p inputs pRef) ≤
    (PressureEstimate.chordGap (sourceLayout p) (inverseValues p inputs.inverseNonnegative) * radius) ^ 2

private theorem scale_pos (p : PreparedRadauTransport3) (inputs : PressureInputs p) :
    0 < 2 * timestepValue p := mul_pos (by norm_num) inputs.timestepPositive

theorem source_residual_eq (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (pRef : Cells (sourceLayout p) → ℝ) :
    pressureResidual p inputs rows pRef = (2 * timestepValue p) • residual p inputs pRef :=
  pressure_residual_eq p inputs rows pRef

theorem dot_rescaled_eq (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (pRef w : Cells (sourceLayout p) → ℝ) :
    dot w (residual p inputs pRef) =
      dot ((2 * timestepValue p)⁻¹ • w) (pressureResidual p inputs rows pRef) := by
  rw [source_residual_eq]
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm, inv_mul_cancel₀ (scale_pos p inputs).ne', one_mul]

private theorem laplacian_smul {cells faces : ℕ} (m : Model cells faces)
    (k : ℝ) (w : Fin cells → ℝ) : m.laplacian (k • w) = k • m.laplacian w := by
  have gradient : m.gradient (k • w) = k • m.gradient w := by
    funext face
    simp only [Model.gradient, Pi.smul_apply, smul_eq_mul]
    ring
  funext cell
  simp only [Model.laplacian, gradient, Pi.smul_apply, smul_eq_mul, Model.divergence, mul_neg, mul_sum]
  apply congrArg Neg.neg
  apply sum_congr rfl
  intro face _
  split_ifs <;> ring

theorem dual_defect_eq (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) (w : Cells (sourceLayout p) → ℝ) :
    PressureDual.dualDefect inputs.admitted (inverseValues p inputs.inverseNonnegative)
      (2 * timestepValue p) (XPatchPressure.signedRow inputs.admitted (geometry.words p))
      ((2 * timestepValue p)⁻¹ • w) = dualDefect p inputs geometry w := by
  simp only [PressureDual.dualDefect, laplacian_smul, smul_smul,
    mul_inv_cancel₀ (scale_pos p inputs).ne', one_smul, dualDefect]

private theorem squareSum_smul {cells : ℕ} (k : ℝ) (r : Fin cells → ℝ) :
    squareSum (k • r) = k ^ 2 * squareSum r := by
  simp only [squareSum, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

private theorem cancel_margin {k : ℝ} (positive : 0 < k) (E P gap radius : ℝ) :
    E * (k ^ 2 * P) ≤ (k * gap * radius) ^ 2 ↔ E * P ≤ (gap * radius) ^ 2 := by
  rw [show E * (k ^ 2 * P) = k ^ 2 * (E * P) by ring,
    show (k * gap * radius) ^ 2 = k ^ 2 * (gap * radius) ^ 2 by ring,
    mul_le_mul_iff_right₀ (sq_pos_of_pos positive)]

theorem margin_iff (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (geometry : PatchGeometry)
    (pRef w : Cells (sourceLayout p) → ℝ) (radius : ℝ) :
    XPatchRadauPressure.PressureMargin p inputs rows geometry pRef ((2 * timestepValue p)⁻¹ • w) radius ↔
      PressureMargin p inputs geometry pRef w radius := by
  unfold XPatchRadauPressure.PressureMargin PressureMargin
  rw [dual_defect_eq, source_residual_eq, squareSum_smul]
  exact cancel_margin (scale_pos p inputs) _ _ _ _

theorem correctedReference_eq (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (geometry : PatchGeometry) (viscous pRef w : Cells (sourceLayout p) → ℝ) :
    XPatchRadauPressure.correctedReference p inputs rows geometry viscous pRef ((2 * timestepValue p)⁻¹ • w) =
      correctedReference p inputs geometry viscous pRef w := by
  rw [XPatchRadauPressure.correctedReference, correctedReference, ← dot_rescaled_eq]

/-- The upper bounds and positive lower gap are supplied by the checker. -/
theorem margin_of_outward (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (geometry : PatchGeometry) (pRef w : Cells (sourceLayout p) → ℝ) {eHi pHi gapLo radius : ℝ}
    (defectUpper : squareSum (dualDefect p inputs geometry w) ≤ eHi)
    (residualUpper : squareSum (residual p inputs pRef) ≤ pHi) (gapPositive : 0 < gapLo)
    (gapLower : gapLo ≤ PressureEstimate.chordGap (sourceLayout p) (inverseValues p inputs.inverseNonnegative))
    (radiusNonnegative : 0 ≤ radius) (checked : eHi * pHi ≤ (gapLo * radius) ^ 2) :
    PressureMargin p inputs geometry pRef w radius := by
  unfold PressureMargin
  calc
    _ ≤ eHi * pHi := mul_le_mul defectUpper residualUpper (squareSum_nonnegative _)
      ((squareSum_nonnegative _).trans defectUpper)
    _ ≤ (gapLo * radius) ^ 2 := checked
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg gapPositive.le radiusNonnegative)
      (mul_le_mul_of_nonneg_right gapLower radiusNonnegative) 2

theorem fold_error (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (geometry : PatchGeometry) (sample : Cells (sourceLayout p) → Aeneas.Std.U64)
    (viscous pRef w : Cells (sourceLayout p) → ℝ) (positive : ∀ axis, 0 < inverseValue p axis)
    {pressureRadius sampleRadius : ℝ} (nonnegative : 0 ≤ pressureRadius)
    (margin : PressureMargin p inputs geometry pRef w pressureRadius)
    (sampleBound : |sampleDefect p inputs geometry sample viscous| ≤ sampleRadius) :
    |XPatchPressure.fold inputs.admitted (geometry.words p) (XPatchPressure.decode sample)
      (pressureValues p inputs 1) - correctedReference p inputs geometry viscous pRef w| ≤
        pressureRadius + sampleRadius := by
  have bound := XPatchRadauPressure.fold_error p inputs rows geometry sample viscous pRef
    ((2 * timestepValue p)⁻¹ • w) positive nonnegative
    ((margin_iff p inputs rows geometry pRef w pressureRadius).mpr margin) sampleBound
  rwa [correctedReference_eq] at bound

end
end Navier.Grid3.XPatchRadauScaledDual

/-- info: 'Navier.Grid3.XPatchRadauScaledDual.source_residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauScaledDual.source_residual_eq

/-- info: 'Navier.Grid3.XPatchRadauScaledDual.dot_rescaled_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauScaledDual.dot_rescaled_eq

/-- info: 'Navier.Grid3.XPatchRadauScaledDual.dual_defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauScaledDual.dual_defect_eq

/-- info: 'Navier.Grid3.XPatchRadauScaledDual.margin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauScaledDual.margin_iff

/-- info: 'Navier.Grid3.XPatchRadauScaledDual.correctedReference_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauScaledDual.correctedReference_eq

/-- info: 'Navier.Grid3.XPatchRadauScaledDual.margin_of_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauScaledDual.margin_of_outward

/-- info: 'Navier.Grid3.XPatchRadauScaledDual.fold_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauScaledDual.fold_error
